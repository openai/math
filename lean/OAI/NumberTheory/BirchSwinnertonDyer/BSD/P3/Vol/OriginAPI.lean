module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Origin
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ClosedImage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.HaarDet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered

/-!
# Integral origins and exact sequences

We calculate the defect in additivity of subgroup volume contributed
by mapping lattices vertically between two exact rows. The relevant
cost is the entropy of the enlargement on the left; it also occurs
in the snake calculation of the change of kernel entropy.

In the main application to localization, the kernel is the increasing
union of its power torsion subgroups. On admissible objects, compactness upgrades finiteness
of each power torsion entropy to finiteness of kernel entropy. This permits
keeping the torsion term throughout the computation. Thus the origin
of the Haar line defined here does not require the initial lattice to
be torsion-free.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat Probe
open RAb
open scoped ENNReal

noncomputable section

universe u
variable {P : Probe.{u}} [P.Saturated] {p : ℕ} {X Y Z : P.RAb}

local notation:max "F" p:max => Frac.functor (some p)
local notation:max "Q" p:max => Frac.obj (some p)
local notation:max "K" f:max => Part.preimage 0 f
local notation:max "I" f:max => Part.image ⊤ f

/-! ## Snake entropy -/
section
omit [P.Saturated]

private lemma range_eq {f : X ⟶ Y} {g : Y ⟶ Z} (e : ExactPair f g) :
    I f = K g := (exact_iff_part _).mp e.exact

lemma price_ker (f : X ⟶ Y) : (kernel f).entropy = h (K f) 0 := by
  rw [← range_eq (.kernel f), h_image_zero]
  rfl

lemma price_coker (f : X ⟶ Y) : (cokernel f).entropy = h ⊤ (I f) := by
  rw [range_eq (.cokernel f), ← h_image, Part.image_top]
  rfl

private lemma group_ker (f : X ⟶ Y) : (K f).IsGroup := Part.IsGroup.bot.preimage f

private lemma group_img (f : X ⟶ Y) : (I f).IsGroup := Part.IsGroup.top.image f

private lemma ker_zero (f : X ⟶ Y) [Mono f] : K f = 0 := by
  rw [← Part.image_zero f, Part.preimage_image_of_mono]

private lemma add_group_h {A B C : X.Part} (ha : A.IsGroup) (hb : B.IsGroup)
    (hba : B ≤ A) (hcb : C ≤ B) :
    h A C = h A B + h B C :=
  h_trans_group ((add_le_add le_rfl hba).trans ha.add_self.le) hb hcb

private lemma plus_h (A : X.Part) {B : X.Part} (hb : B.IsGroup) :
    h (A+B) B = h A B :=
  le_antisymm (by simpa [hb.add_self] using h_add_add_le A B B B)
    (h_mono_left (Part.le_add_l ..) _)

section

variable {X' Y' : P.RAb} {f : X ⟶ Y} {f' : X' ⟶ Y'}
  {a : X ⟶ X'} {b : Y ⟶ Y'}
  (sq : a ≫ f' = f ≫ b)
include sq

private lemma im_le : I a ≤ (I b).preimage f' := by
  rw [← Part.image_le_iff_le_preimage, ← Part.image_comp, sq, Part.image_comp]
  exact Part.image_mono b le_top

private lemma ker_le : (K a).image f ≤ K b := by
  rw [Part.image_le_iff_le_preimage, ← Part.preimage_comp, ← sq, Part.preimage_comp]
  exact Part.preimage_mono a bot_le

private lemma im_eq [Epi f] : (I a).image f' = I b := by
  rw [← Part.image_comp, sq, Part.image_comp, Part.image_top]

private lemma ker_eq [Mono f'] : (K b).preimage f = K a := by
  rw [← Part.preimage_comp, ← sq, Part.preimage_comp, ker_zero]

lemma price_ker_le [Mono f] :
    (kernel a).entropy ≤ (kernel b).entropy := by
  rw [price_ker, price_ker, ← h_image_zero _ f]
  exact h_mono_left (ker_le sq) _

lemma price_coker_le [Epi f'] :
    (cokernel b).entropy ≤ (cokernel a).entropy := by
  rw [price_coker, price_coker, ← Part.image_top f', h_image]
  exact h_anti_right ⊤ (im_le sq)

end

section

variable {X' Y' Z' : P.RAb}
  {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
  {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
  (e : IsSES f g) (e' : IsSES f' g')
  (l : a ≫ f' = f ≫ b) (r : b ≫ g' = g ≫ c)

include e e' l r

/-- Change of kernel entropy for a map of exact rows. -/
lemma price_kernel_exact :
    (kernel b).entropy + h ((I b).preimage f') (I a) =
      (kernel a).entropy + (kernel c).entropy := by
  have := e.mono
  have := e'.mono
  have := e.epi
  have ff := range_eq e.toExactPair
  have ff' := range_eq e'.toExactPair
  have step :
      h ((I b).preimage f') (I a) = h (K c) ((K b).image g) := by
    rw [← h_image_of_mono _ _ f', Part.image_preimage, inf_comm,
      ← Part.image_preimage, ← Part.image_comp, l, Part.image_comp, h_image,
      Part.preimage_image, ff', ← Part.preimage_comp, r, Part.preimage_comp,
      ff, add_comm, ← Part.preimage_image, h_preimage_of_epi]
  have left :
      h (K b) 0 = h ((K b).image g) 0 + h (K a) 0 := by
    rw [add_group_h (group_ker b) ((group_ker a).image f) (ker_le l) (Part.nonneg _),
      h_image_zero, ← ker_eq l, Part.image_preimage, h_inf_self', ff, ← h_image]
  rw [price_ker, price_ker, price_ker, step, left,
    add_group_h (group_ker c) ((group_ker b).image g) (ker_le r) (Part.nonneg _)]
  ac_rfl

/-- Change of cokernel entropy for a map of exact rows. -/
lemma price_cokernel_exact :
    (cokernel b).entropy + h ((I b).preimage f') (I a) =
      (cokernel a).entropy + (cokernel c).entropy := by
  have := e.epi
  have := e'.epi
  have plus : (I c).preimage g' = I f' + I b := by
    rw [← im_eq r, Part.preimage_image, range_eq e'.toExactPair, add_comm]
  rw [price_coker, price_coker, price_coker,
    add_group_h .top ((group_img c).preimage g') le_top (im_le r),
    ← h_image, Part.image_top, plus, plus_h _ (group_img b), h_image,
    add_group_h .top ((group_img b).preimage f') le_top (im_le l)]
  ac_rfl

end

/-! ## Compact objects with small reduction data -/

private lemma nat_sq (p : ℕ) (f : X ⟶ Y) :
    (p • 𝟙 X) ≫ f = f ≫ (p • 𝟙 Y) := by
  rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Category.comp_id]

lemma finite_ker_of_mono (hy : LCFinite (kernel (p • 𝟙 Y))) (f : X ⟶ Y) [Mono f] :
    LCFinite (kernel (p • 𝟙 X)) :=
  ne_top_of_le_ne_top hy (price_ker_le (nat_sq p f))

lemma finite_coker_of_epi (hx : LCFinite (cokernel (p • 𝟙 X))) (f : X ⟶ Y) [Epi f] :
    LCFinite (cokernel (p • 𝟙 Y)) :=
  ne_top_of_le_ne_top hx (price_coker_le (nat_sq p f))

private lemma small_rows (p : ℕ) {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g) :
    ∃ d : ℝ≥0∞,
      (LCFinite (kernel (p • 𝟙 Y)) ∧ d ≠ ⊤ ↔
        LCFinite (kernel (p • 𝟙 X)) ∧ LCFinite (kernel (p • 𝟙 Z))) ∧
      (LCFinite (cokernel (p • 𝟙 Y)) ∧ d ≠ ⊤ ↔
        LCFinite (cokernel (p • 𝟙 X)) ∧ LCFinite (cokernel (p • 𝟙 Z))) := by
  unfold LCFinite
  simp only [← ENNReal.add_ne_top]
  exact ⟨_, by rw [price_kernel_exact e e (nat_sq p f) (nat_sq p g)],
    by rw [price_cokernel_exact e e (nat_sq p f) (nat_sq p g)]⟩

private lemma factor_left (f : X ⟶ Y) : IsSES (kernel.ι f) (factorThruImage f) := by
  refine ⟨?_, inferInstance, inferInstance⟩
  rw [← exactPair_comp_mono_iff (image.ι f), image.fac]
  exact .kernel _

private lemma factor_right (f : X ⟶ Y) : IsSES (image.ι f) (cokernel.π f) := by
  refine ⟨?_, inferInstance, inferInstance⟩
  rw [← exactPair_epi_comp_iff (factorThruImage f), image.fac]
  exact .cokernel _

end

lemma Tiny.left (hY : Tiny p Y) (hZ : Tiny p Z)
    {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g) : Tiny p X := by
  have := e.mono
  have k := finite_ker_of_mono hY.finite_kernel f
  obtain ⟨_, ek, ec⟩ := small_rows p e
  have d := (ek.mpr ⟨k, hZ.finite_kernel⟩).2
  exact ⟨((hY.compact.lc.ses hZ.compact.lc e).compact.mp hY.compact).1,
    k, (ec.mp ⟨hY.finite_cokernel, d⟩).1⟩

lemma Tiny.right (hX : Tiny p X) (hY : Tiny p Y)
    {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g) : Tiny p Z := by
  have := e.epi
  have c := finite_coker_of_epi hY.finite_cokernel g
  obtain ⟨_, ek, ec⟩ := small_rows p e
  have d := (ec.mpr ⟨hX.finite_cokernel, c⟩).2
  let i := (cokernelIsCokernel f).coconePointUniqueUpToIso e.isCokernel
  exact ⟨(hX.compact.cokernel hY.compact f).iso i, (ek.mp ⟨hY.finite_kernel, d⟩).2, c⟩

lemma Tiny.extension (hX : Tiny p X) (hZ : Tiny p Z) (hY : LC Y)
    {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g) : Tiny p Y := by
  obtain ⟨_, ek, ec⟩ := small_rows p e
  exact ⟨hX.compact.extension hZ.compact hY e,
    (ek.mpr ⟨hX.finite_kernel, hZ.finite_kernel⟩).1,
    (ec.mpr ⟨hX.finite_cokernel, hZ.finite_cokernel⟩).1⟩

lemma Tiny.iso (hX : Tiny p X) (e : X ≅ Y) : Tiny p Y := by
  exact ⟨hX.compact.iso e, finite_ker_of_mono hX.finite_kernel e.inv,
    finite_coker_of_epi hX.finite_cokernel e.hom⟩

-- Uniform saturation hypothesis.
omit [P.Saturated] in
lemma Tiny.of_finite [P.Saturated] {p : ℕ} {X : P.RAb} (hX : LCFinite X) : Tiny p X := by
  exact ⟨hX.compact, hX.of_mono (kernel.ι _), hX.of_epi (cokernel.π _)⟩

lemma Tiny.of_isZero (hX : IsZero X) : Tiny p X := by
  exact .of_finite (.of_isZero hX)

lemma Tiny.biprod (hX : Tiny p X) (hY : Tiny p Y) : Tiny p (X ⊞ Y) := by
  exact hX.extension hY (hX.compact.biprod hY.compact).lc
    (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact.ses

lemma Tiny.image (hX : Tiny p X) (hY : Tiny p Y) (f : X ⟶ Y) :
    Tiny p (image f) := by
  exact ⟨hX.compact.image hY.compact.lc f, finite_ker_of_mono hY.finite_kernel (image.ι f),
    finite_coker_of_epi hX.finite_cokernel (factorThruImage f)⟩

lemma Tiny.kernel (hX : Tiny p X) (hY : Tiny p Y) (f : X ⟶ Y) :
    Tiny p (kernel f) := by
  exact hX.left (hX.image hY f) (factor_left f)

lemma Tiny.cokernel (hX : Tiny p X) (hY : Tiny p Y) (f : X ⟶ Y) :
    Tiny p (cokernel f) := by
  exact (hX.image hY f).right hY (factor_right f)

/-! ## Localization -/

local notation:max "η" p:max => Frac.ι (some p)

section
omit [P.Saturated]

lemma stage_cover (q : Option ℕ) (X : P.RAb) :
    ⨆ n, I (Frac.ι_n q X n) = (⊤ : (Frac.obj q X).Part) := by
  apply top_unique
  intro U x _
  rw [Part.iSup_apply]
  have w : Loc (fun a => ∃ n y, Frac.ι_n q X n y = (Frac.obj q X).res a x) :=
    (isFilteredColimit (colimit.isColimit (Frac.tower q X))).surj x
  refine w.mono ?_
  rintro V a ⟨n, y, hy⟩
  rw [← hy]
  exact ⟨n, Part.mem_image _ trivial⟩

lemma entropy_frac_le (q : Option ℕ) (X : P.RAb) :
    (Frac.obj q X).entropy ≤ X.entropy := by
  change h ⊤ 0 ≤ _
  rw [← stage_cover, h_iSup]
  refine iSup_le fun n => ?_
  rw [h_image]
  exact h_le_entropy ..

lemma finite_frac (q : Option ℕ) (hX : LCFinite X) :
    LCFinite (Frac.obj q X) :=
  ne_top_of_le_ne_top hX (entropy_frac_le q X)

lemma ker_stage_cover (q : Option ℕ) (X : P.RAb) :
    (⨆ n, K (Frac.block q 0 n • 𝟙 X)) = K (Frac.ι q X) := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    have e : (Frac.block q 0 n • 𝟙 X) ≫ Frac.ι_n q X n = Frac.ι q X := by
      rw [Preadditive.nsmul_comp, Category.id_comp, Frac.ι_n_zero]
    rw [← e, Part.preimage_comp]
    exact Part.preimage_mono _ bot_le
  · intro U x hx
    rw [Part.iSup_apply]
    have e : Frac.ι q X x = Frac.ι q X 0 := by simpa using hx
    refine ((isFilteredColimit (colimit.isColimit (Frac.tower q X))).inj (j := 0) e).mono ?_
    rintro V a ⟨n, f, ef⟩
    refine ⟨n, ?_⟩
    have w : (Frac.tower q X).map f = Frac.block q 0 n • 𝟙 X := by
      have d : (Frac.block q 0 0 • 𝟙 X) ≫ (Frac.tower q X).map f =
          𝟙 X ≫ (Frac.block q 0 n • 𝟙 X) := ((Frac.base q X).naturality f).symm
      rwa [Frac.block_zero, one_smul, Category.id_comp, Category.id_comp] at d
    rw [w] at ef
    simpa using ef

/-- Price of the kernel and cokernel is subadditive under composition. -/
lemma price_ker_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) :
    (kernel (f ≫ g)).entropy ≤ (kernel f).entropy + (kernel g).entropy := by
  rw [price_ker, price_ker, price_ker, Part.preimage_comp, add_comm]
  exact (h_triangle _ (K f) _).trans (add_le_add (h_preimage_le ..) le_rfl)

lemma price_coker_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) :
    (cokernel (f ≫ g)).entropy ≤ (cokernel f).entropy + (cokernel g).entropy := by
  rw [price_coker, price_coker, price_coker, Part.image_comp, add_comm]
  exact (h_triangle _ (I g) _).trans (add_le_add le_rfl (h_image_le ..))

private lemma mul_sq (m n : ℕ) (X : P.RAb) :
    (m * n) • 𝟙 X = (m • 𝟙 X) ≫ (n • 𝟙 X) := by
  rw [mul_smul, Preadditive.nsmul_comp, Category.id_comp]

lemma price_ker_power_le (p : ℕ) (X : P.RAb) (n : ℕ) :
    (kernel (p ^ n • 𝟙 X)).entropy ≤ (n : ℝ≥0∞) * (kernel (p • 𝟙 X)).entropy := by
  induction n with
  | zero => rw [pow_zero, one_smul, price_ker, ker_zero, h_self]; exact bot_le
  | succ n ih =>
    rw [pow_succ, mul_sq, Nat.cast_succ, add_mul, one_mul]
    exact (price_ker_comp_le ..).trans (add_le_add ih le_rfl)

lemma price_coker_power_le (p : ℕ) (X : P.RAb) (n : ℕ) :
    (cokernel (p ^ n • 𝟙 X)).entropy ≤ (n : ℝ≥0∞) * (cokernel (p • 𝟙 X)).entropy := by
  induction n with
  | zero => rw [pow_zero, one_smul, price_coker, Part.image_top, h_self]; exact bot_le
  | succ n ih =>
    rw [pow_succ, mul_sq, Nat.cast_succ, add_mul, one_mul]
    exact (price_coker_comp_le ..).trans (add_le_add ih le_rfl)

end

lemma Adm.iso (hX : Adm p X) (e : X ≅ Y) : Adm p Y := by
  exact ⟨hX.toTiny.iso e, hX.rational.iso ((F p).mapIso e)⟩

lemma Adm.of_finite (hX : LCFinite X) : Adm p X := by
  exact ⟨.of_finite hX, (finite_frac _ hX).lc⟩

lemma Adm.of_isZero (hX : IsZero X) : Adm p X := by
  exact .of_finite (.of_isZero hX)

lemma Adm.biprod (hX : Adm p X) (hY : Adm p Y) : Adm p (X ⊞ Y) := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (F p : P.RAb ⥤ P.RAb)
  exact ⟨hX.toTiny.biprod hY.toTiny,
    (hX.rational.biprod hY.rational).iso ((F p).mapBiprod X Y).symm⟩

lemma Adm.kernel (hX : Adm p X) (hY : Adm p Y) (f : X ⟶ Y) :
    Adm p (kernel f) := by
  exact ⟨hX.toTiny.kernel hY.toTiny f,
    (hX.rational.kernel hY.rational _).iso (PreservesKernel.iso (F p) f).symm⟩

lemma Adm.of_exact (hY : Adm p Y) (hZ : Adm p Z)
    {f : X ⟶ Y} {g : Y ⟶ Z} [Mono f] (e : ExactPair f g) :
    Adm p X := by
  exact (hY.kernel hZ g).iso ((kernelIsKernel g).conePointUniqueUpToIso e.isKernel)

omit [P.Saturated] in
private lemma ker_top (f : X ⟶ Y) (z : IsZero Y) : K f = ⊤ := by
  rw [z.eq_of_tgt f 0]
  ext
  simp

private lemma some_positive (A : ℕ → X.Part) (cover : ⨆ n, A n = ⊤) :
    ∃ n, vol (A n) ≠ ⊥ := by
  have v : vol (⊤ : X.Part) ≠ ⊥ := vol_top_ne_bot
  rw [← cover, vol_iSup] at v
  simpa using v

lemma finite_of_zero_frac (hc : LCCompact X)
    (hk : LCFinite (kernel (p • 𝟙 X))) (z : IsZero (Q p X)) : LCFinite X := by
  obtain ⟨n, hn⟩ := some_positive _
    ((ker_stage_cover (some p) X).trans (ker_top _ z))
  rw [Frac.block_some] at hn
  unfold LCFinite
  rw [← h_add_top (K (p ^ n • 𝟙 X)), ← price_ker]
  exact ENNReal.add_ne_top.mpr ⟨hc.h_ne_top hn _, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by simp) hk) (price_ker_power_le p X n)⟩

lemma Adm.finite_of_zero (hX : Adm p X) (z : IsZero (Q p X)) :
    LCFinite X := by
  exact finite_of_zero_frac hX.compact hX.finite_kernel z

lemma Adm.finite_kernel_ι (hX : Adm p X) :
    LCFinite (Limits.kernel (Frac.ι (some p) X)) := by
  refine finite_of_zero_frac (p := p) (hX.compact.kernel hX.rational _)
    (finite_ker_of_mono hX.finite_kernel (kernel.ι _)) ?_
  rw [IsZero.iff_id_eq_zero, ← cancel_mono ((F p).map (kernel.ι _)), Category.id_comp,
    zero_comp, ← cancel_mono ((F p).map (η p X)), ← Functor.map_comp,
    kernel.condition, Functor.map_zero, zero_comp]

lemma positive_frac (q : Option ℕ) (hl : LC (Frac.obj q X)) :
    vol (I (Frac.ι q X)) ≠ ⊥ := by
  obtain ⟨n, hn⟩ := some_positive _ (stage_cover q X)
  have hi := (Frac.isLocal_obj q X).isIso_block 0 n
  have v := hl.vol_image_ne_bot (Frac.block q 0 n • 𝟙 _) hn
  rwa [← Part.image_comp, Preadditive.comp_nsmul, Category.comp_id, Frac.ι_n_zero] at v

lemma Adm.finiteVol (hX : Adm p X) :
    FiniteVol ((⊤ : X.Part).image (Frac.ι (some p) X)) := by
  exact ⟨positive_frac _ hX.rational, hX.compact.vol_image_ne_top hX.rational _ _⟩

lemma Adm.generator_of_zero (hX : Adm p X) (z : IsZero (Q p X)) :
    generator p X = -X.entropy.toReal := by
  have v := hX.finiteVol.coe_volR
  rw [vol_of_isZero z, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at v
  rw [generator, price_ker, ker_top _ z, v, sub_zero]
  rfl

/-! ## The integral generators -/

private lemma vol_enlarge (hl : LC X) {A B : X.Part}
    (ha : A.IsGroup) (j : B ≤ A) (hb : vol B ≠ ⊥) :
    vol A = ↑(h A B) + vol B :=
  le_antisymm (vol_le (.inl hb))
    ((hl.pad_sub A B).trans
      (vol_mono ((Part.sub_mono le_rfl j).trans ha.sub_self.le)))

private lemma price_vol_exact {X' Y' Z' : P.RAb}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    (e : IsSES f g) (e' : LC.SES f' g')
    (l : a ≫ f' = f ≫ b) (r : b ≫ g' = g ≫ c)
    (ha : vol (I a) ≠ ⊥) :
    ↑(kernel b).entropy + vol (I b) =
      (↑(kernel a).entropy + vol (I a)) + (↑(kernel c).entropy + vol (I c)) +
      defect f' g' := by
  have := e.epi
  rw [e'.vol_group (group_img b), im_eq r,
    vol_enlarge e'.left ((group_img b).preimage f') (im_le l) ha,
    add_left_comm (vol (I c)), ← add_assoc, ← add_assoc,
    ← EReal.coe_ennreal_add]
  rw [price_kernel_exact e (show IsSES f' g' from e'.shortExact.ses) l r, EReal.coe_ennreal_add]
  ac_rfl

lemma Adm.coe_neg_generator (hX : Adm p X) :
    ↑(-generator p X) = ↑(Limits.kernel (η p X)).entropy + vol (I (η p X)) := by
  rw [generator, sub_eq_add_neg, neg_add, neg_neg, neg_neg, EReal.coe_add,
    hX.finiteVol.coe_volR, EReal.coe_ennreal_toReal hX.finite_kernel_ι]

private lemma frac_ses (hY : Adm p Y) (hZ : Adm p Z)
    {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g) :
    LC.SES ((F p).map f) ((F p).map g) :=
  hY.rational.ses hZ.rational (e.map _)

lemma generator_exact (hX : Adm p X) (hY : Adm p Y) (hZ : Adm p Z)
    {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g) :
    generator p Y =
      generator p X + generator p Z - defect ((F p).map f) ((F p).map g) := by
  have w := price_vol_exact e (frac_ses hY hZ e) (Frac.ι_map ..) (Frac.ι_map ..) hX.finiteVol.ne_bot
  rw [← hX.coe_neg_generator, ← hY.coe_neg_generator, ← hZ.coe_neg_generator,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at w
  linear_combination -w

/-! ## The index -/

lemma index_comp {f : Q p X ⟶ Q p Y} {g : Q p Y ⟶ Q p Z}
    (hf : Comparable f) (hg : Comparable g) :
    index (f ≫ g) = index f + index g := by
  have := hf.isIso
  have := hg.isIso
  unfold index
  rw [hf.left.rational.logDet_comp]
  abel

lemma index_exact {X' Y' Z' : P.RAb}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {a : Q p X ⟶ Q p X'} {b : Q p Y ⟶ Q p Y'} {c : Q p Z ⟶ Q p Z'}
    (e : IsSES f g) (e' : IsSES f' g')
    (ha : Comparable a) (hb : Comparable b) (hc : Comparable c)
    (h : a ≫ (F p).map f' = (F p).map f ≫ b)
    (k : b ≫ (F p).map g' = (F p).map g ≫ c) :
    index b = index a + index c := by
  have := ha.isIso
  have := hb.isIso
  have := hc.isIso
  have d := (frac_ses hb.left hc.left e).defect_naturality
    (frac_ses hb.right hc.right e') a b c h k
  unfold index
  rw [generator_exact ha.left hb.left hc.left e,
    generator_exact ha.right hb.right hc.right e']
  linear_combination d

lemma Comparable.lengths {f : X ⟶ Y} (h : Comparable ((F p).map f)) :
    LCFinite (kernel f) ∧ LCFinite (cokernel f) ∧
    index ((F p).map f) = (cokernel f).entropy.toReal - (kernel f).entropy.toReal := by
  have := h.isIso
  have w : (F p).map (factorThruImage f) ≫ (F p).map (image.ι f) = (F p).map f := by
    rw [← Functor.map_comp, image.fac]
  have := mono_of_mono_fac w
  have := epi_of_epi_fac w
  have ii := isIso_of_mono_of_epi ((F p).map (factorThruImage f))
  have jj := isIso_of_mono_of_epi ((F p).map (image.ι f))
  have l := factor_left f
  have r := factor_right f
  have zk := (l.map (F p)).isIso_g_iff.mp ii
  have zc := (r.map (F p)).isIso_f_iff.mp jj
  have hi : Adm p (image f) :=
    ⟨h.left.toTiny.image h.right.toTiny f,
      h.left.rational.iso (asIso ((F p).map (factorThruImage f)))⟩
  have hk := h.left.kernel h.right f
  have hc : Adm p (cokernel f) :=
    ⟨h.left.toTiny.cokernel h.right.toTiny f, .of_isZero zc⟩
  refine ⟨hk.finite_of_zero zk, hc.finite_of_zero zc, ?_⟩
  rw [index, ← w, h.left.rational.logDet_comp,
    generator_exact hk h.left hi l, defect_of_isZero_left (frac_ses h.left hi l) zk,
    generator_exact hi h.right hc r, defect_of_isZero_right (frac_ses h.right hc r) zc,
    hk.generator_of_zero zk, hc.generator_of_zero zc]
  abel

lemma index_map {f : X ⟶ Y} (h : Comparable ((F p).map f)) :
    index ((F p).map f) = (cokernel f).entropy.toReal - (kernel f).entropy.toReal := by
  exact h.lengths.2.2

lemma Adm.index_iso (hX : Adm p X) (f : X ⟶ Y) [IsIso f] :
    index ((F p).map f) = 0 := by
  have h : Comparable ((F p).map f) := ⟨hX, hX.iso (asIso f), inferInstance⟩
  rw [index_map h, price_ker, price_coker, ker_zero, Part.image_top,
    h_self, h_self, sub_self]

lemma Adm.index_self (hX : Adm p X) :
    index (𝟙 (Q p X)) = 0 := by
  rw [← (F p).map_id X]
  exact hX.index_iso (𝟙 X)

lemma index_zero (hX : Adm p X) (hY : Adm p Y)
    (zX : IsZero (Q p X)) (zY : IsZero (Q p Y)) (f : Q p X ⟶ Q p Y) :
    index f = Y.entropy.toReal - X.entropy.toReal := by
  have := zX.isIso zY f
  rw [index, hX.generator_of_zero zX, hY.generator_of_zero zY, logDet_of_isZero zX]
  abel

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
