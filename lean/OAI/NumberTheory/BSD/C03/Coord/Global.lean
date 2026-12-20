module

public import OAI.NumberTheory.BSD.C03.Coord.Twist
public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.C03.Lit.Rank
import OAI.NumberTheory.BSD.C03.Lit.Cost
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.Cat.Arrow.Rank

/-!
# Global coordinates

The coordinate functor on good matrices has the expected formal properties:

* Literal normalized ranks, hence equality up to vanishing normalized rank error implies
  equality. Applies in particular to scalars.
* Scalar action is the tensor-central action.
* Images/kernel/preimages preserve finiteness of prices. Price bounds.
* Integral arrows with or without twists.
* Binary sums, reindexing.
-/

noncomputable section
public section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Classical

namespace OAI.NumberTheory.BSD.AC.Coord
open Lit Space

variable {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω)
variable {X Y Z W : Space} {f g : X.Mat Y}

/-! ## Rank, equality, additivity -/

theorem rank_obj (X : Space) : (c.obj X).rank = X.rank c.U := by
  have h := c.len_range (X := X) .one
  rw [c.map_one, Hom.range_id, Mat.rank_one] at h
  exact h

theorem map_eq_zero_iff (hf : f.Good Ω) : c.map f = 0 ↔ f.rank c.U = 0 := by
  rw [← c.len_range hf]
  exact Hom.rk_eq_zero.symm

theorem map_zero (h : X.grade = Y.grade) :
    c.map (0 : X.Mat Y) = 0 :=
  (c.map_eq_zero_iff (.zero h)).mpr Mat.rank_zero

theorem map_neg (hf : f.Good Ω) :
    c.map (-f) = -c.map f := by
  rw [eq_neg_iff_add_eq_zero, ← c.map_add hf.neg hf, neg_add_cancel, c.map_zero hf.grade]

theorem map_sub (hf : f.Good Ω) (hg : g.Good Ω) :
    c.map (f - g) = c.map f - c.map g := by
  rw [sub_eq_add_neg, c.map_add hf hg.neg, c.map_neg hg, sub_eq_add_neg]

theorem map_inj (hf : f.Good Ω) (hg : g.Good Ω) :
    c.map f = c.map g ↔ (f - g).rank c.U = 0 := by
  rw [← c.map_eq_zero_iff (hf.sub hg), c.map_sub hf hg, sub_eq_zero]

theorem map_eq_zero (hf : f.Good Ω)
    (h : ∀ᶠ D in (c.U : Filter ℕ+), f D = 0) :
    c.map f = 0 := by
  apply (c.map_eq_zero_iff hf).mpr
  rw [← Mat.rank_zero (X := X) (Y := Y) (U := c.U)]
  exact Mat.rank_congr rfl (h.mono fun D hD => congrArg Matrix.rank hD)

theorem map_congr (hf : f.Good Ω) (hg : g.Good Ω)
    (h : ∀ᶠ D in (c.U : Filter ℕ+), f D = g D) :
    c.map f = c.map g := by
  rw [← sub_eq_zero, ← c.map_sub hf hg]
  exact c.map_eq_zero (hf.sub hg) (h.mono fun _ => sub_eq_zero.mpr)

theorem map_congr_dlarge (hf : f.Good Ω)
    (h : ∀ᶠ D in dlarge, f D = g D) :
    c.map f = c.map g :=
  c.map_congr hf (hf.congr h) (h.filter_mono c.large)

theorem map_injective_iff (hf : f.Good Ω) :
    Injective (c.map f) ↔ f.rank c.U = X.rank c.U := by
  rw [← c.len_range hf, ← c.rank_obj]
  exact Hom.rk_eq_src.symm

theorem map_surjective_iff (hf : f.Good Ω) :
    Surjective (c.map f) ↔ f.rank c.U = Y.rank c.U := by
  rw [← c.len_range hf, ← c.rank_obj]
  exact Hom.rk_eq_tgt.symm

theorem injective_map_of_eventually (hf : f.Good Ω)
    (h : ∀ᶠ D in (c.U : Filter ℕ+), (f D).rank = Fintype.card (X.idx D)) :
    Injective (c.map f) := by
  rw [c.map_injective_iff hf, ← Mat.rank_one]
  refine Mat.rank_congr rfl (h.mono fun D hD => ?_)
  rw [Mat.one_apply, Matrix.rank_one, hD]

theorem surjective_map_of_eventually (hf : f.Good Ω)
    (h : ∀ᶠ D in (c.U : Filter ℕ+), (f D).rank = Fintype.card (Y.idx D)) :
    Surjective (c.map f) := by
  rw [c.map_surjective_iff hf, ← Mat.rank_one]
  refine Mat.rank_congr hf.grade (h.mono fun D hD => ?_)
  rw [Mat.one_apply, Matrix.rank_one, hD]

theorem map_sum {ι : Type*} {t : Finset ι} {f : ι → X.Mat Y}
    (h : X.grade = Y.grade) (hf : ∀ i ∈ t, (f i).Good Ω) :
    c.map (∑ i ∈ t, f i) = ∑ i ∈ t, c.map (f i) := by
  induction t using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, c.map_zero h]
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert hi, Finset.sum_insert hi, c.map_add hf.1 (.sum h hf.2), ih hf.2]

theorem map_nsmul (hf : f.Good Ω) (n : ℕ) :
    c.map (n • f) = n • c.map f := by
  induction n with
  | zero => rw [zero_smul, zero_smul, c.map_zero hf.grade]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, c.map_add (hf.nsmul n) hf, ih]

theorem map_zsmul (hf : f.Good Ω) (n : ℤ) :
    c.map (n • f) = n • c.map f := by
  induction n using Int.negInduction with
  | nat n => simpa only [natCast_zsmul] using c.map_nsmul hf n
  | neg ih n => rw [neg_smul, neg_smul, c.map_neg (hf.zsmul _), ih]

/-! ## Scalars -/

variable {s t : ℕ+ → ℂ}

theorem bijective_map_scalar (hs : (Mat.scalar .unit s).Good Ω) (X : Space)
    (h : ∀ᶠ D in (c.U : Filter ℕ+), s D ≠ 0) :
    Bijective (c.map (.scalar X s)) :=
  ⟨(c.map_injective_iff hs.scalar).mpr (Mat.rank_scalar h),
    (c.map_surjective_iff hs.scalar).mpr (Mat.rank_scalar h)⟩

theorem scalar_bijective (hs : (Mat.scalar .unit s).Good Ω)
    (h : ∀ᶠ D in (c.U : Filter ℕ+), s D ≠ 0) :
    Bijective (c.scalar s) := by
  rw [scalar_def]
  exact c.unitIso.fiber.bijective.comp
    ((c.bijective_map_scalar hs _ h).comp c.unitIso.fiber.symm.bijective)

@[simp] theorem scalar_zero : c.scalar 0 = 0 := by
  rw [scalar_def, Mat.scalar_zero, c.map_zero rfl, Hom.zero_comp, Hom.comp_zero]

theorem scalar_neg (hs : (Mat.scalar .unit s).Good Ω) :
    c.scalar (-s) = -c.scalar s := by
  rw [scalar_def, Mat.scalar_neg, c.map_neg hs, scalar_def, Hom.neg_comp, Hom.comp_neg]

theorem scalar_sub (hs : (Mat.scalar .unit s).Good Ω) (ht : (Mat.scalar .unit t).Good Ω) :
    c.scalar (s - t) = c.scalar s - c.scalar t := by
  have h : (Mat.scalar .unit (-t)).Good Ω := by rw [Mat.scalar_neg]; exact ht.neg
  rw [sub_eq_add_neg, c.scalar_add hs h, c.scalar_neg ht, sub_eq_add_neg]

theorem scalar_eq_zero_iff (hs : (Mat.scalar .unit s).Good Ω) :
    c.scalar s = 0 ↔ ∀ᶠ D in (c.U : Filter ℕ+), s D = 0 := by
  refine ⟨fun e => ?_, fun h => ?_⟩
  · by_contra hn
    have hb := c.scalar_bijective hs (Ultrafilter.eventually_not.mpr hn)
    rw [e] at hb
    have eq := Hom.rk_eq_src.mpr hb.1
    rw [Hom.rk_zero, TensorVol.vol_unit] at eq
    exact zero_ne_one eq
  · have h' : ∀ᶠ D in (c.U : Filter ℕ+), Mat.scalar .unit s D = 0 := by
      filter_upwards [h] with D hD
      rw [Mat.scalar_apply, hD, zero_smul]
    rw [scalar_def, c.map_eq_zero hs h', Hom.zero_comp, Hom.comp_zero]

theorem scalar_inj (hs : (Mat.scalar .unit s).Good Ω) (ht : (Mat.scalar .unit t).Good Ω) :
    c.scalar s = c.scalar t ↔ ∀ᶠ D in (c.U : Filter ℕ+), s D = t D := by
  have h : (Mat.scalar .unit (s - t)).Good Ω := by rw [Mat.scalar_sub]; exact hs.sub ht
  rw [← sub_eq_zero, ← c.scalar_sub hs ht, c.scalar_eq_zero_iff h]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem scalar_comp_unitIso (s : ℕ+ → ℂ) :
    c.scalar s ∘ₒ c.unitIso.fiber.hom = c.unitIso.fiber.hom ∘ₒ c.map (.scalar .unit s) := by
  rw [scalar_def]
  ext; simp [Iso.hom_apply]

theorem map_smul_unitLeft (hs : (Mat.scalar .unit s).Good Ω) (hf : f.Good Ω) :
    c.map (s • f) ∘ₒ (c.obj X).fiber.unitLeft.hom =
    (c.obj Y).fiber.unitLeft.hom ∘ₒ c.scalar s ⊗ₕ c.map f := by
  let j := c.unitIso.fiber.hom
  have hj : Surjective (j ⊗ₕ (c.obj X).fiber.id) :=
    (c.unitIso.fiber.tens (.refl _)).surjective
  apply (Hom.cancel_right hj).mp
  apply (Hom.cancel_right (c.tensIso .unit X).fiber.surjective).mp
  simp only [j, Hom.assoc]
  rw [← c.unitLeft, ← c.map_mul (hf.smul hs) .unitLeft,
    ← Mat.scalar_tens_via_unitLeft, c.map_mul .unitLeft (hs.tens hf), c.unitLeft]
  rw [Hom.assoc, Hom.assoc, c.tens_nat hs hf,
    ← Hom.assoc (_ ⊗ₕ _), ← Hom.assoc (c.scalar s ⊗ₕ _),
    ← Hom.tens_comp, ← Hom.tens_comp, scalar_comp_unitIso, Hom.id_comp, Hom.comp_id]

theorem map_scalar_unitLeft (hs : (Mat.scalar .unit s).Good Ω) (X : Space) :
    c.map (.scalar X s) ∘ₒ (c.obj X).fiber.unitLeft.hom =
    (c.obj X).fiber.unitLeft.hom ∘ₒ c.scalar s ⊗ₕ (c.obj X).fiber.id := by
  rw [Mat.scalar, c.map_smul_unitLeft hs .one, c.map_one]

/-! ## Prices -/

theorem good_ker (hf : f.Good Ω) :
    (c.obj X).Good (c.map f).ker := by
  obtain ⟨d, hd⟩ := hf.exists_cost
  exact (c.integral hf.grade hd).lift.good_ker

theorem good_range (hf : f.Good Ω) :
    (c.obj Y).Good (c.map f).range := by
  obtain ⟨d, hd⟩ := hf.exists_cost
  exact (c.good_tw d _ _).mp (c.integral hf.grade hd).lift.good_range

theorem good_map (hf : f.Good Ω) {U : (c.obj X).Cut} (h : (c.obj X).Good U) :
    (c.obj Y).Good ((c.map f).map U) := by
  obtain ⟨d, hd⟩ := hf.exists_cost
  exact (c.good_tw d _ _).mp (h.map (c.integral hf.grade hd).lift)

theorem good_comap (hf : f.Good Ω) {V : (c.obj Y).Cut} (h : (c.obj Y).Good V) :
    (c.obj X).Good ((c.map f).comap V) := by
  obtain ⟨d, hd⟩ := hf.exists_cost
  exact ((c.good_tw d _ _).mpr h).comap (c.integral hf.grade hd).lift

@[simp] theorem mass_obj (X : Space) : (c.obj X).mass = 0 :=
  (c.neutral X).1.trans (zero_mul _)

theorem deg_nonpos (U : (c.obj X).Cut) : (c.obj X).deg U ≤ 0 :=
  ((c.neutral X).2 U).trans_eq (by rw [zero_mul, WithBot.coe_zero])

variable {d : Budget Ω}

theorem deg_le (h : X.grade = Y.grade) (hf : f.Cost d)
    (U : (c.obj X).Cut) :
    (c.obj X).deg U ≤ (c.obj X).deg (U ⊓ (c.map f).ker)
      + (↑(d.degree * len ((c.map f).map U)) + (c.obj Y).deg ((c.map f).map U)) := by
  rw [← c.deg_tw d]
  exact (c.integral h hf).lift.deg_le U

theorem deg_le_map (h : X.grade = Y.grade) (hf : f.Cost d)
    (U : (c.obj X).Cut) :
    (c.obj X).deg U ≤ ↑(d.degree * len ((c.map f).map U)) + (c.obj Y).deg ((c.map f).map U) :=
  (c.deg_le h hf U).trans (add_le_of_nonpos_left (c.deg_nonpos _))

theorem deg_ker_range (h : X.grade = Y.grade) (hf : f.Cost d) :
    ↑(-(d.degree * f.rank c.U)) ≤ (c.obj X).deg (c.map f).ker + (c.obj Y).deg (c.map f).range := by
  have e := c.deg_le h hf ⊤
  rw [Bundle.deg_top, c.mass_obj, WithBot.coe_zero, top_inf_eq, Hom.map_top,
    c.len_range (hf.good h), add_left_comm] at e
  replace e := add_le_add (le_refl (↑(-(d.degree * f.rank c.U)) : WithBot ℝ)) e
  rwa [← add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, zero_add, add_zero] at e

theorem deg_ker (h : X.grade = Y.grade) (hf : f.Cost d) :
    ↑(-(d.degree * f.rank c.U)) ≤ (c.obj X).deg (c.map f).ker :=
  (c.deg_ker_range h hf).trans (add_le_of_nonpos_right (c.deg_nonpos _))

theorem deg_range (h : X.grade = Y.grade) (hf : f.Cost d) :
    ↑(-(d.degree * f.rank c.U)) ≤ (c.obj Y).deg (c.map f).range :=
  (c.deg_ker_range h hf).trans (add_le_of_nonpos_left (c.deg_nonpos _))

/-! ## Integral maps -/

@[expose] def lift (h : X.grade = Y.grade) (hf : f.Cost (0 : Budget Ω)) :
    c.obj X ⟶ᵦ c.obj Y :=
  (c.integral_map h hf).lift

@[simp] theorem lift_fiber (h : X.grade = Y.grade) (hf : f.Cost (0 : Budget Ω)) :
    (c.lift h hf).fiber = c.map f := rfl

theorem lift_isStrict (h : X.grade = Y.grade) (hf : f.Cost (0 : Budget Ω)) :
    (c.lift h hf).IsStrict := by
  rw [(c.lift h hf).isStrict_iff_deg]
  apply le_antisymm (c.lift h hf).mass_le_deg
  rw [c.mass_obj, WithBot.coe_zero]
  exact add_nonpos (c.deg_nonpos _) (c.deg_nonpos _)

@[expose] def liftTw (d e : Budget Ω) (h : X.grade = Y.grade) (hf : f.Cost (e-d)) :
    c.tw d (c.obj X) ⟶ᵦ c.tw e (c.obj Y) :=
  (c.integral_map_tw d e h hf).lift

@[simp] theorem liftTw_fiber (d e : Budget Ω) (h : X.grade = Y.grade) (hf : f.Cost (e-d)) :
    (c.liftTw d e h hf).fiber = c.map f := rfl

theorem liftTw_bijective (d e : Budget Ω) (h : X.grade = Y.grade) (hf : f.Cost (e-d))
    (hdeg : d.degree = e.degree) (hb : Bijective (c.map f)) :
    Bijective (c.liftTw d e h hf).obj := by
  have hr : (c.obj X).rank = (c.obj Y).rank := Hom.vol_eq hb
  apply (c.liftTw d e h hf).bijective_obj hb
  rw [c.mass_tw, c.mass_tw, c.mass_obj, c.mass_obj, hdeg, hr]

theorem map_reindex_bijective (h : X.grade = Y.grade) (e : ∀ D, X.idx D ≃ Y.idx D) :
    Bijective (c.map (.reindex e)) := by
  let e' := fun D => (e D).symm
  have g : (Mat.reindex e).Good Ω := .reindex _ h
  have g' : (Mat.reindex e').Good Ω := .reindex _ h.symm
  have i : LeftInverse (c.map (.reindex e')) (c.map (.reindex e)) := by
    have f := (c.map_mul g' g).symm
    rw [Mat.reindex_symm_mul_reindex, c.map_one] at f
    exact DFunLike.congr_fun f
  have s : RightInverse (c.map (.reindex e')) (c.map (.reindex e)) := by
    have f := (c.map_mul g g').symm
    rw [Mat.reindex_mul_reindex_symm, c.map_one] at f
    exact DFunLike.congr_fun f
  exact ⟨i.injective, s.surjective⟩

def reindexIso (h : X.grade = Y.grade) (e : ∀ D, X.idx D ≃ Y.idx D) :
    c.obj X ≅ᵦ c.obj Y :=
  let f := c.lift h (.reindex e)
  f.toIso (f.bijective_obj (c.map_reindex_bijective h e) (by rw [c.mass_obj, c.mass_obj]))

@[simp] theorem reindexIso_hom (h : X.grade = Y.grade) (e : ∀ D, X.idx D ≃ Y.idx D) :
    (c.reindexIso h e).fiber.hom = c.map (.reindex e) := by
  rw [reindexIso]
  rfl

@[simp] theorem reindexIso_symm_hom (h : X.grade = Y.grade) (e : ∀ D, X.idx D ≃ Y.idx D) :
    (c.reindexIso h e).fiber.symm.hom = c.map (.reindex fun D => (e D).symm) := by
  apply (Hom.cancel_right (c.reindexIso h e).fiber.surjective).mp
  rw [Iso.symm_hom_comp, reindexIso_hom, ← c.map_mul (.reindex _ h.symm) (.reindex e h),
    Mat.reindex_symm_mul_reindex, c.map_one]

/-! ## Binary sums -/

section
variable (h : X.grade = Y.grade)
include h

private theorem desc_prod_map :
    (c.map (.inl X Y)).desc (c.map (.inr X Y)) ∘ₒ
    (c.map (.fst X Y)).prod (c.map (.snd X Y)) = (c.obj (X.sum Y)).fiber.id := by
  rw [Hom.desc_prod,
    ← c.map_mul (.inl h) (.fst h), ← c.map_mul (.inr h) (.snd h),
    ← c.map_add (.mul (.inl h) (.fst h)) (.mul (.inr h) (.snd h)),
    Mat.inl_fst_add_inr_snd, c.map_one]

theorem prod_map_bijective :
    Bijective ((c.map (.fst X Y)).prod (c.map (.snd X Y))) := by
  have hi : LeftInverse ((c.map (.inl X Y)).desc (c.map (.inr X Y)))
      ((c.map (.fst X Y)).prod (c.map (.snd X Y))) :=
    DFunLike.congr_fun (c.desc_prod_map h)
  refine ⟨hi.injective, Hom.rk_eq_tgt.mp ?_⟩
  rw [Hom.rk_eq_src.mpr hi.injective, vol_prod]
  change (c.obj _).rank = (c.obj X).rank + (c.obj Y).rank
  rw [c.rank_obj, c.rank_obj, c.rank_obj, Space.rank_sum c.large h]

end

def sumIso (h : X.grade = Y.grade) :
    c.obj (X.sum Y) ≅ᵦ c.obj X ×ᵦ c.obj Y :=
  let h₁ := (Mat.Good.fst (Ω := Ω) h).grade
  let h₂ := (Mat.Good.snd (Ω := Ω) h).grade
  let f := (c.lift h₁ .fst).prod (c.lift h₂ .snd)
  f.toIso (f.bijective_obj (c.prod_map_bijective h)
    (by rw [Bundle.mass_prod, c.mass_obj, c.mass_obj, c.mass_obj, add_zero]))

theorem sumIso_hom (h : X.grade = Y.grade) :
    (c.sumIso h).fiber.hom = (c.map (.fst X Y)).prod (c.map (.snd X Y)) := by
  rw [sumIso]
  rfl

theorem sumIso_symm_hom (h : X.grade = Y.grade) :
    (c.sumIso h).fiber.symm.hom = (c.map (.inl X Y)).desc (c.map (.inr X Y)) := by
  apply (Hom.cancel_right (c.sumIso h).fiber.surjective).mp
  rw [Iso.symm_hom_comp, sumIso_hom]
  exact (c.desc_prod_map h).symm

theorem map_fromRows {f : Z.Mat X} {g : Z.Mat Y} (hf : f.Good Ω) (hg : g.Good Ω)
    (h : X.grade = Y.grade) :
    c.map (f.fromRows g) = (c.sumIso h).fiber.symm.hom ∘ₒ (c.map f).prod (c.map g) := by
  rw [Mat.fromRows_eq, c.map_add (.mul (.inl h) hf) (.mul (.inr h) hg),
    c.map_mul (.inl h) hf, c.map_mul (.inr h) hg, sumIso_symm_hom]
  rfl

theorem map_fromCols {f : X.Mat Z} {g : Y.Mat Z} (hf : f.Good Ω) (hg : g.Good Ω)
    (h : X.grade = Y.grade) :
    c.map (f.fromCols g) = (c.map f).desc (c.map g) ∘ₒ (c.sumIso h).fiber.hom := by
  rw [Mat.fromCols_eq, c.map_add (.mul hf (.fst h)) (.mul hg (.snd h)),
    c.map_mul hf (.fst h), c.map_mul hg (.snd h), sumIso_hom]
  rfl

theorem ker_map_fromRows {f : Z.Mat X} {g : Z.Mat Y} (hf : f.Good Ω) (hg : g.Good Ω) :
    (c.map (f.fromRows g)).ker = (c.map f).ker ⊓ (c.map g).ker := by
  rw [c.map_fromRows hf hg (hf.grade.symm.trans hg.grade), Hom.ker_comp,
    Hom.ker_eq_bot.mpr (Iso.symm _).bijective.1, Hom.comap_bot]
  ext x
  exact ⟨fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩,
    fun e => Prod.ext e.1 e.2⟩

theorem range_map_fromCols {f : X.Mat Z} {g : Y.Mat Z} (hf : f.Good Ω) (hg : g.Good Ω) :
    (c.map (f.fromCols g)).range = (c.map f).range ⊔ (c.map g).range := by
  rw [c.map_fromCols hf hg (hf.grade.trans hg.grade.symm), Hom.range_comp, Iso.range_hom,
    Hom.map_top]
  ext z
  rw [Hom.mem_range, Cut.mem_sup]
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨_, Hom.range_mem _ x, _, Hom.range_mem _ y, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨x,rfl⟩ := Hom.mem_range.mp hu
    obtain ⟨y,rfl⟩ := Hom.mem_range.mp hv
    exact ⟨(x,y),rfl⟩

end OAI.NumberTheory.BSD.AC.Coord
