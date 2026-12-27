module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Uniting separated scores

How to move between the separated and unseparated lattices,
tracking costs, distances, spectators, and further charges.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FullSha

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open BSD.SharedCat P2 P2.H
open scoped SimpleScore

variable {A : Arith} {I : Type*}

/-- Presentation by a direct sum with error quotient C. -/
structure Unite (B : A.C) (D : I → A.C) (C : A.C) where
  S : A.C
  p : Parts D S
  i : B ⟶ S
  q : S ⟶ C
  zero : i ≫ q = 0
  short : (ShortComplex.mk i q zero).ShortExact

namespace Unite

variable {B : A.C} {D : I → A.C} {C : A.C} (W : Unite B D C)

def leg (j : I) : B ⟶ D j := W.i ≫ W.p.π j
def vent (j : I) : D j ⟶ C := W.p.ι j ≫ W.q

instance : Mono W.i := W.short.mono_f
instance : Epi W.q := W.short.epi_g

lemma image : imageSubobject W.i = kernelSubobject W.q :=
  (ShortComplex.exact_iff_image_eq_kernel _).mp W.short.exact

include W in
lemma degree [Fintype I] : deg B = ∑ j, deg (D j) - deg C := by
  rw [← W.p.deg_eq_sum, eq_sub_iff_add_eq]
  exact (deg_shortExact W.short).symm

lemma mass_S [Torsion C] : mass W.S = mass B := by
  exact (mass_shortExact W.short).trans (by change mass B + mass C = _; simp; rw [mass_eq_zero]; infer_instance)

instance [Torsion C] : IsIso (A.η.map W.i) :=
  isIso_of_mono_of_len_le _ W.mass_S.le

instance [∀ j, Bundle (D j)] : Bundle W.S := W.p.bundle

variable (u v : ∀ j, Cut (D j))

/-- United cut. -/
def meet : Cut B := pullCut W.i (W.p.gen.stack u)

lemma le_meet (x : Cut B) :
    x ≤ W.meet u ↔ ∀ j, pushCut (W.leg j) x ≤ u j := by
  rw [meet, ← Subobject.push_le_iff_le_pull, Parts.le_stack]
  simp only [Parts.gen_π, leg, pushCut_comp]

lemma size_meet [Fintype I] [Torsion C] :
    size (W.meet u) = ∑ j, size (u j) := by
  rw [meet, size_pullCut_iso, Parts.size_stack_gen]

lemma rational_meet (hu : ∀ j, Rational (u j)) : Rational (W.meet u) :=
  (W.p.rational_stack u hu).pull _

lemma inf_meet : W.meet u ⊓ W.meet v = W.meet fun j => u j ⊓ v j := by
  apply eq_of_forall_le_iff
  intro x
  simp only [le_meet, le_inf_iff, forall_and]

lemma cutDeg_meet [Fintype I] (hu : ∀ j, Rational (u j)) :
    cutDeg (W.meet u) = ∑ j, cutDeg (u j) -
      subdeg (Finset.univ.sup fun j => (sat (u j)).push (W.vent j)) := by
  have he : (sat (W.p.gen.stack u)).push W.q =
      Finset.univ.sup fun j => (sat (u j)).push (W.vent j) := by
    apply eq_of_forall_ge_iff
    intro
    rw [W.p.sat_stack u hu, Parts.push_stack_le, Finset.sup_le_iff]
    simp only [vent, Finset.mem_univ, true_implies]
  rw [← he, ← W.p.cutDeg_stack u hu, subdeg_push, subdeg_sat, sub_sub_cancel,
    ← W.image, inf_comm, ← Subobject.push_pull, subdeg_push_mono,
    ← (W.p.rational_stack u hu).sat_pull]
  rfl

variable [Fintype I] (f g : ∀ j, SimpleScore (Cut (D j)))

/-- United score. -/
def unite : SimpleScore (Cut B) := (W.p.flags f).pullCut W.i

lemma level_unite (t : ℝ) :
    (W.unite f).level t = W.meet (fun j => (f j).level t) := rfl

lemma rational_unite (hf : ∀ j, (f j).Rational) : (W.unite f).Rational :=
  fun _ => W.rational_meet _ (fun j => hf j _)

lemma unite_mono (h : ∀ j, f j ≤ g j) : W.unite f ≤ W.unite g :=
  SimpleScore.pull_mono _ (W.p.gen.score_mono h)

lemma unite_const (r : ℝ) : W.unite (fun _ => SimpleScore.const r) = SimpleScore.const r := by
  rw [unite, Parts.flags, Parts.score_const]
  exact SimpleScore.pull_const ..

lemma bounds {r : ℝ} (h : ∀ j, 0 ≤ f j ∧ f j ≤ SimpleScore.const r) :
    0 ≤ W.unite f ∧ W.unite f ≤ SimpleScore.const r :=
  ⟨(W.unite_const 0).symm.le.trans (W.unite_mono _ _ fun j => (h j).1),
    (W.unite_mono _ _ fun j => (h j).2).trans (W.unite_const r).le⟩

section fee
open MeasureTheory SimpleScore

variable [Torsion C] [Bundle B] [∀ j, Bundle (D j)]

/-- Length of image at the score level t. -/
def release (t : ℝ) : ℝ :=
  subdeg (Finset.univ.sup fun j => (P2.H.sat ((f j).level t)).push (W.vent j))

lemma cost_diff (r : ℝ) (hf : ∀ j, (f j).Rational) (hg : ∀ j, (g j).Rational)
    (bf : ∀ j, 0 ≤ f j ∧ f j ≤ const r) (bg : ∀ j, 0 ≤ g j ∧ g j ≤ const r)
    (fi : IntegrableOn (W.release f) (Set.Ioc 0 r)) (gi : IntegrableOn (W.release g) (Set.Ioc 0 r))
    (hs : ∀ j t, size ((f j).level t) = size ((g j).level t)) :
    (W.unite f).cost - (W.unite g).cost =
      ((∫ t in Set.Ioc (0:ℝ) r, W.release f t) - ∫ t in Set.Ioc (0:ℝ) r, W.release g t) +
      ∑ j, ((f j).cost - (g j).cost) := by
  obtain ⟨lf, uf⟩ := W.bounds f bf
  obtain ⟨lg, ug⟩ := W.bounds g bg
  let μ := volume.restrict (Set.Ioc (0:ℝ) r)
  have hμ (X : A.C) [Bundle X] (x : SimpleScore (Cut X)) :
      Integrable (fun t => cutCost (x.level t)) μ := x.integrable_cost.integrableOn
  rw [cost_integral_Ioc lf uf, cost_integral_Ioc lg ug, ← integral_sub (hμ _ _) (hμ _ _),
    ← integral_sub fi gi]
  let h j t := cutCost ((f j).level t) - cutCost ((g j).level t)
  have hm j : Integrable (h j) μ := (hμ _ _).sub (hμ _ _)
  have he j : (f j).cost - (g j).cost = ∫ t, h j t ∂μ := by
    rw [cost_integral_Ioc (bf j).1 (bf j).2, cost_integral_Ioc (bg j).1 (bg j).2,
      ← integral_sub (hμ _ _) (hμ _ _)]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun j _ => hm j),
    ← integral_add (Integrable.sub' fi gi) (integrable_finsetSum _ (fun j _ => hm j))]
  congr 1
  funext t
  simp only [level_unite, release, h, cutCost, size_meet, hs]
  rw [W.cutDeg_meet _ (fun j => hf j t), W.cutDeg_meet _ (fun j => hg j t)]
  simp only [Finset.sum_sub_distrib]
  ring

end fee

variable [Torsion C] [Bundle B] [∀ j, Bundle (D j)]

omit [Fintype I] in
lemma isIso_red {d e : Depth A} (he : e.Kills C) (hd : d.Coprm e) :
    IsIso (d.redMap W.i) := by
  have : Epi (d.redMap W.i) := hd.epi_redMap _ (by
    rw [W.image, ← Subobject.pull_bot, ← Subobject.push_le_iff_le_pull, e.push_down_of_epi,
      (e.kills_iff_down).mp he])
  apply isIso_of_epi_of_deg_le _
    ((mass_eq_zero.mpr inferInstance).trans (mass_eq_zero.mpr inferInstance).symm)
  rw [d.deg_red, d.deg_red, W.mass_S]

lemma pushSpec (hf : ∀ j, (f j).Rational) (d : Depth A) [IsIso (d.redMap W.i)] :
    ((W.unite f).spec d (W.rational_unite _ hf)).push (d.redMap W.i) =
    (W.p.red d).score (fun j => (f j).spec d (hf j)) := by
  rw [← W.p.spec_flags f hf]
  refine SimpleScore.ext fun t => ?_
  rw [SimpleScore.level_push, SimpleScore.level_spec, SimpleScore.level_spec]
  have hs : pushCut W.i ((W.unite f).level t) = (W.p.flags f).level t :=
    pushCut_pullCut_of_epi ..
  have hr := W.rational_unite f hf t
  rw [← hs]
  apply eq_of_le_of_size_le (d.spec_push_le hr _)
  rw [d.size_spec (hr.push _), size_pushCut_mono, size_eq_subdeg, subdeg_push_mono,
    ← size_eq_subdeg, d.size_spec hr]

lemma distance (hf : ∀ j, (f j).Rational) (hg : ∀ j, (g j).Rational)
    {d e : Depth A} (he : e.Kills C) (hd : d.Coprm e) :
    ((W.unite f).spec d (W.rational_unite _ hf)).d₁
      ((W.unite g).spec d (W.rational_unite _ hg)) =
      ∑ j, ((f j).spec d (hf j)).d₁ ((g j).spec d (hg j)) := by
  have := W.isIso_red he hd
  rw [← SimpleScore.d₁_push_torsion (p := d.redMap W.i),
    W.pushSpec f hf, W.pushSpec g hg, Parts.d₁_score_torsion]

end Unite
end BSD.FullSha

namespace BSD.FullSha

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open BSD.SharedCat P2 P2.H
open scoped SimpleScore

namespace Unite

variable {A : Arith} {I : Type*} {B C : A.C} {D D' : I → A.C}
  (W : Unite B D C) {M C' : A.C}

def reframe (p : Parts D B) (e : ∀ j, D j ≅ D' j) : Parts D' B where
  ι j := (e j).inv ≫ p.ι j
  π j := p.π j ≫ (e j).hom
  ι_π j := by simp
  ι_π_ne h := by simp [p.ι_π_ne_assoc h]
  sum_id := by simpa using p.sum_id

lemma reframe_stack (p : Parts D B) (e : ∀ j, D j ≅ D' j) (u : ∀ j, Cut (D j)) :
    (reframe p e).gen.stack (fun j => pushCut (e j).hom (u j)) = p.gen.stack u := by
  simpa only [pushCut_id] using
    (p.pushCut_stack (reframe p e) u (𝟙 B) (fun j => (e j).hom)
      (fun j => by simp [reframe])).symm

variable [Bundle M] (e : ∀ j, D j ⊗ M ≅ D' j) (r : C ⊗ M ≅ C')

/-- Tensor the presentation by a bundle and reframe. -/
def tx : Unite (B ⊗ M) D' C' where
  S := W.S ⊗ M
  i := W.i ▷ M
  p := reframe (W.p.right M) e
  q := W.q ▷ M ≫ r.hom
  zero := by rw [← Category.assoc, ← comp_whiskerRight, W.zero]; simp
  short := by
    refine ShortComplex.ShortExact.mk' ?_ (show Mono (W.i ▷ M) from inferInstance)
      (show Epi (_ ≫ r.hom) from inferInstance)
    rw [ShortComplex.exact_iff_image_eq_kernel]
    change _ = kernelSubobject (_ ≫ _)
    simp
    exact (ShortComplex.exact_iff_image_eq_kernel _).mp
      (W.short.map_of_exact (tensorRight M)).exact

lemma leg_tx (j) : (W.tx e r).leg j = W.leg j ▷ M ≫ (e j).hom := by
  simp [leg, tx, reframe, Parts.right_π]

lemma vent_tx (j) : (W.tx e r).vent j = (e j).inv ≫ W.vent j ▷ M ≫ r.hom := by
  simp [vent, tx, reframe, Parts.right_ι]

lemma tensor_meet (u : ∀ j, Cut (D j)) (y : Cut M) :
    W.meet u ⊗ₖ y = (W.tx e r).meet (fun j => pushCut (e j).hom (u j ⊗ₖ y)) := by
  simp only [meet, tx]
  rw [reframe_stack, ← Parts.tensorCut_stack, ← tensorHom_id, pullCut_tensor,
    pullCut_id, tensorHom_id, pullCut_bot_of_mono, bot_sup_eq]

lemma tensor_unite [Fintype I] (f : ∀ j, SimpleScore (Cut (D j))) (Y : SimpleScore (Cut M)) :
    W.unite f ⊠ₐ Y = (W.tx e r).unite (fun j => e j ▶ₐ (f j ⊠ₐ Y)) := by
  have h : Mono (A.η.map (W.i ⊗ₘ 𝟙 M)) := by rw [tensorHom_id]; infer_instance
  have ht := SimpleScore.pullCut_tensor_scores (k := W.p.flags f) (l := Y) W.i (𝟙 M)
  have hy : Y.pullCut (𝟙 M) = Y := SimpleScore.ext fun _ => pullCut_id _
  rw [hy] at ht
  rw [unite, ← ht, Parts.tensor_flags]
  apply SimpleScore.ext
  intro t
  simp only [SimpleScore.level_pullCut, level_unite, SimpleScore.level_slideIso, meet, tx]
  rw [reframe_stack, tensorHom_id]
  rfl

lemma slide [Fintype I] [Torsion C] (a : B ≅ B) (b : ∀ j, D j ≅ D j)
    (h : ∀ j, a.hom ≫ W.leg j = W.leg j ≫ (b j).hom)
    (f : ∀ j, SimpleScore (Cut (D j))) :
    a ▶ₐ W.unite f = W.unite (fun j => b j ▶ₐ f j) := by
  refine SimpleScore.ext fun t => ?_
  simp only [SimpleScore.level_slideIso, level_unite]
  apply eq_of_le_of_size_le
  · rw [le_meet]
    intro j
    rw [← pushCut_comp, h, pushCut_comp]
    exact pushCut_mono _ ((W.le_meet _ _).mp le_rfl j)
  · simp only [size_pushCut_mono, size_meet, le_refl]

end Unite
end BSD.FullSha

namespace BSD.FullSha

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open BSD.SharedCat P2 P2.H
open scoped SimpleScore

namespace Unite

variable {A : Arith} {I : Type*} {B C : A.C} {D D' : I → A.C}
  (W : Unite B D C) (l : ∀ j, D' j ⟶ D j) [∀ j, Mono (l j)]

lemma tighten (K : Subobject B)
    (hK : K = (W.p.stack (fun j => imageSubobject (l j))).pull W.i)
    {d e : Depth A} (he : e.Kills C) (hde : d.Coprm e)
    (hl : ∀ j, d.down _ ≤ imageSubobject (l j)) :
    ∃ V : Unite (K : A.C) D' C,
      (∀ j, V.leg j ≫ l j = K.arrow ≫ W.leg j) ∧
      (∀ j, V.vent j = l j ≫ W.vent j) := by
  let s j := imageSubobject (l j)
  let H := W.p.stack s
  change K = H.pull W.i at hK
  have map : Subobject.MapsTo W.i K H := Subobject.push_le_iff_le_pull.mpr hK.le
  have z : map.restrict ≫ H.arrow ≫ W.q = 0 := by
    rw [map.restrict_arrow_assoc, W.zero, comp_zero]
  have sh : (ShortComplex.mk _ _ z).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.exact_iff_image_eq_kernel]
      change imageSubobject map.restrict = kernelSubobject (H.arrow ≫ W.q)
      apply Subobject.push_injective H.arrow
      rw [← Subobject.image_comp, map.restrict_arrow,
        Subobject.image_comp, imageSubobject_mono, Subobject.mk_arrow,
        Subobject.kernel_comp, Subobject.push_pull, imageSubobject_mono,
        Subobject.mk_arrow, hK, Subobject.push_pull,
        W.image, inf_comm]
    · change Mono map.restrict
      have : Mono (map.restrict ≫ H.arrow) := by rw [map.restrict_arrow]; infer_instance
      exact mono_of_mono _ H.arrow
    · change Epi (H.arrow ≫ W.q)
      rw [← Subobject.image_eq_top_iff, Subobject.image_comp, imageSubobject_mono,
        Subobject.mk_arrow, ← top_le_iff,
        ← hde.down_sup C, (e.kills_iff_down).mp he, sup_bot_eq, ← d.push_down_of_epi W.q]
      apply Subobject.push_mono
      rw [W.p.down_stack d]
      exact W.p.stack_mono hl
  let e' (j) : (s j : A.C) ≅ D' j := Subobject.isoOfMkEqMk (s j).arrow (l j)
    (by rw [Subobject.mk_arrow, ← imageSubobject_mono])
  have h₁ j : (e' j).hom ≫ l j = (s j).arrow := by simp [e']
  have h₂ j : (e' j).inv ≫ (s j).arrow = l j := by rw [← h₁]; simp
  refine ⟨⟨H, reframe (W.p.stacked s) e', map.restrict, _, z, sh⟩, fun j => ?_, fun j => ?_⟩
  · simp only [leg, reframe, Category.assoc, h₁, Parts.stacked_π_arrow]
    exact map.restrict_arrow_assoc _
  · simp only [vent, reframe, Category.assoc]
    rw [Parts.stacked_ι_arrow_assoc, ← Category.assoc, h₂]

omit [∀ j, Mono (l j)] in
lemma le_fmap {K : Subobject B}
    (hK : K = (W.p.stack (fun j => imageSubobject (l j))).pull W.i)
    {M : A.C} [Bundle M] (S : Subobject (B ⊗ M)) :
    S ≤ imageSubobject (K.arrow ▷ M) ↔
    ∀ j, S.push (W.leg j ▷ M) ≤ imageSubobject (l j ▷ M) := by
  change S ≤ K.fmap (tensorRight M) ↔ _
  rw [hK, Subobject.fmap_pull, Parts.fmap_stack]
  refine (Parts.le_pull_stack _ ((tensorRight M).map W.i) S).trans ?_
  refine forall_congr' fun j => ?_
  rw [Subobject.fmap_image, Subobject.push_le_iff_le_pull, leg, comp_whiskerRight]
  rfl

omit [∀ j, Mono (l j)] in
lemma tightenGate {K : Subobject B}
    (hK : K = (W.p.stack (fun j => imageSubobject (l j))).pull W.i)
    {M : A.C} [Bundle M] (a : Gate B M) (b : ∀ j, Gate (D j) M) (c : ∀ j, Gate (D' j) M)
    (ha : ∀ j, Gate.Hom (W.leg j) a (b j)) (hc : ∀ j, Gate.Hom (l j) (c j) (b j)) :
    ∃ g, Gate.Hom K.arrow g a := by
  apply Gate.exists_restrict
  unfold Gate.Hom at *
  rw [W.le_fmap l hK]
  intro j
  rw [← Subobject.push_comp, ha, Subobject.push_comp]
  refine le_trans (Subobject.push_mono _ ((W.le_fmap l hK _).mp le_rfl j)) ?_
  rw [← Subobject.image_comp, ← hc]
  rw [Subobject.image_comp, ← Subobject.push_top (l j ▷ M)]
  exact Subobject.push_mono _ le_top

end Unite
end BSD.FullSha

end OAI.NumberTheory.BirchSwinnertonDyer
